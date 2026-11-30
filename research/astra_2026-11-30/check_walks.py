"""Construct and check anchored walks on a balanced complete bipartite core minus a matching.
Python 3, standard library only. See proof.md for JSON input and the proof.
"""
import argparse
import itertools
import json
import random
from collections import deque


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rotate(path, target, graph):
    index = path.index(target)
    require(index >= 2 and target in graph[path[0]], "illegal front backbite")
    return path[:index][::-1] + path[index:]


def valid(path, graph):
    return len(set(path)) == len(path) and all(v in graph[u] for u, v in zip(path, path[1:]))


def check_trace(path, pivots, goal, graph, emit=False):
    anchor = path[-1]
    require(valid(path, graph), "bad start")
    for target in pivots:
        front = path[0]
        path = rotate(path, target, graph)
        require(path[-1] == anchor and valid(path, graph), "bad intermediate path")
        if emit:
            print(f"[{front} -> {target}] {list(path)}")
    require(path == goal, "wrong destination")


def bfs(graph, start, end=None):
    seen = {start: None}
    queue = deque([start])
    while queue:
        path = queue.popleft()
        if path == end:
            pivots = []
            while seen[path] is not None:
                path, pivot = seen[path]
                pivots.append(pivot)
            return pivots[::-1]
        for pivot in path[2:]:
            if pivot not in graph[path[0]]:
                continue
            nxt = rotate(path, pivot, graph)
            if nxt not in seen:
                seen[nxt] = (path, pivot)
                queue.append(nxt)
    require(end is None, "BFS found no route")
    return set(seen)


def normalize(path, graph, side):
    pivots = []
    while any(side[u] == side[v] for u, v in zip(path, path[1:])):
        front = path[0]
        opposite_edges = [(u, v) for u, v in zip(path, path[1:])
                          if side[u] == side[v] != side[front]]
        require(opposite_edges, "endpoint count failed")
        target = next((v for u, v in opposite_edges if v in graph[front]), None)
        if target is None:
            require(len(opposite_edges) == 1, "missing edges do not form a matching")
            z, w = opposite_edges[0]
            # w is the only vertex across the cut missed by front.
            for i in range(2, len(path)):
                g, y = path[i-1:i+1]
                if (side[y] != side[front] and y in graph[front] and
                        side[g] == side[front] and z in graph[g] and w in graph[g]):
                    path = rotate(path, y, graph)
                    pivots.append(y)
                    target = max((z, w), key=path.index)
                    break
            require(target is not None, "neutral move missing")
        path = rotate(path, target, graph)
        pivots.append(target)
    return path, pivots


def assign_gaps(order, available, graph):
    # Match each gap between consecutive vertices to a distinct vertex.
    holder = {}
    def augment(gap, visited):
        for x in available:
            if x in visited or order[gap] not in graph[x] or order[gap+1] not in graph[x]:
                continue
            visited.add(x)
            if x not in holder or augment(holder[x], visited):
                holder[x] = gap
                return True
        return False
    for gap in range(len(order)-1):
        require(augment(gap, set()), "Hall matching failed")
    return {gap: x for x, gap in holder.items()}


def alternate_walk(path, goal, graph, side):
    if path == goal:
        return []
    if len(path) == 10:
        # Limit BFS to alternating paths even when G has additional same-side edges.
        cross = {u: {v for v in graph[u] if side[v] != side[u]} for u in path}
        return bfs(cross, path, goal)
    anchor = path[-1]
    U = sorted(u for u in path if side[u] != side[anchor])
    V = sorted(v for v in path if side[v] == side[anchor] and v != anchor)
    y, a = path[-3:-1]
    d, f = goal[-3:-1]
    pairs = []
    if (y, a) != (d, f):
        if y == d or a == f:
            pairs.append(next((s, t) for s in V for t in U if
                              s not in (y, d) and t not in (a, f) and
                              anchor in graph[t] and s in graph[t]))
        pairs.append((d, f))

    pivots = []
    for d, f in pairs:
        y, a = path[-3:-1]
        order = [d] + [v for v in V if v not in (d, y)] + [y]
        fill = assign_gaps(order, [u for u in U if u not in (a, f)], graph)
        center = [d]
        for gap, v in enumerate(order[1:]):
            center.extend([fill[gap], v])
        bridge = (f, *center, a, anchor)
        require(valid(bridge, graph), "invalid bridge")
        pivots.extend(alternate_walk(path[:-2], bridge[:-2], graph, side))
        pivots.append(anchor)
        path = rotate(bridge, anchor, graph)
    pivots.extend(alternate_walk(path[:-2], goal[:-2], graph, side))
    return pivots


def solve(path, goal, graph, side):
    require(set(path) == set(goal) == set(side) and len(path) == len(goal)
            and valid(path, graph) and valid(goal, graph) and path[-1] == goal[-1],
            "invalid path pair")
    A, B = [{u for u in side if side[u] == k} for k in (0, 1)]
    require(len(A) == len(B) >= 5, "both parts must have size at least five")
    for left, right in ((A, B), (B, A)):
        require(all(len(right - graph[u]) <= 1 for u in left), "more than one missing neighbour")
    p, first = normalize(path, graph, side)
    q, last = normalize(goal, graph, side)
    return first + alternate_walk(p, q, graph, side) + last[::-1]


def core(h, missing):
    return {i: {j for j in range(2*h) if (i < h) != (j < h)
                and not (i % h == j % h < missing)} for i in range(2*h)}


def check_base():
    for missing in range(6):
        graph = core(5, missing)
        for index in ([0] if missing == 5 else [missing] if missing == 0 else [0, missing]):
            b = 5 + index
            paths = set()
            for A in itertools.permutations(range(5)):
                for B in itertools.permutations(set(range(5, 10)) - {b}):
                    path = tuple(x for pair in zip(A, B+(b,)) for x in pair)
                    if valid(path, graph):
                        paths.add(path)
            reached = bfs(graph, min(paths))
            require(paths == reached, "base case disconnected")
            print(f"h=5 missing={missing} anchor_incident={index < missing} paths={len(paths)}")


def check_samples():
    rng = random.Random(261105068)
    count = 0
    for h in (5, 6, 7, 8):
        side = {v: int(v>=h) for v in range(2*h)}
        for pure in (True, False):
            for _ in range(10):
                graph = core(h, rng.randrange(h+1))
                if not pure:
                    for u, v in itertools.combinations(graph, 2):
                        if side[u] == side[v] and rng.random() < .7:
                            graph[u].add(v)
                            graph[v].add(u)
                anchor = rng.randrange(2*h)
                def draw():
                    if pure:
                        U = [v for v in graph if side[v] != side[anchor]]
                        V = [v for v in graph if side[v] == side[anchor] and v != anchor]
                        while True:
                            rng.shuffle(U)
                            rng.shuffle(V)
                            p = tuple(x for pair in zip(U, V+[anchor]) for x in pair)
                            if valid(p, graph):
                                return p
                    pool = [v for v in graph if v != anchor]
                    while True:
                        rng.shuffle(pool)
                        p = (*pool, anchor)
                        if valid(p, graph):
                            return p
                p, q = draw(), draw()
                check_trace(p, solve(p, q, graph, side), q, graph)
                count += 1
    print(f"validated {count} constructive walks, h=5,6,7,8")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', help='JSON with parts, undirected edges, start, goal')
    args = parser.parse_args()
    if args.input:
        with open(args.input) as source:
            job = json.load(source)
        side = {v: k for k, part in enumerate(job['parts']) for v in part}
        graph = {v: set() for v in side}
        for u, v in job['edges']:
            graph[u].add(v)
            graph[v].add(u)
        p, q = tuple(job['start']), tuple(job['goal'])
        check_trace(p, solve(p, q, graph, side), q, graph, emit=True)
    else:
        check_base()
        check_samples()
