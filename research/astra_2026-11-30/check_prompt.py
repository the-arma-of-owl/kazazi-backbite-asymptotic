"""Replay the two explicit walks and independently compute their shortest lengths."""
from collections import deque
from itertools import combinations
from check_walks import check_trace, require


def reachable(graph, start, suffix_length):
    anchor_suffix = start[-suffix_length:]
    distances = {start: 0}
    todo = deque([start])
    while todo:
        path = todo.popleft()
        for j in range(2, len(path)):
            if path[j] not in graph[path[0]]:
                continue
            candidate = tuple(reversed(path[:j])) + path[j:]
            if candidate[-suffix_length:] != anchor_suffix or candidate in distances:
                continue
            distances[candidate] = distances[path] + 1
            todo.append(candidate)
    return distances


def make_graph(edges):
    result = {v: set() for v in range(10)}
    for u, v in edges:
        result[u].add(v)
        result[v].add(u)
    return result


def run():
    graph = make_graph((i, j) for i, j in combinations(range(10), 2) if (i-j)%2)
    p, q = tuple(range(10)), (0,3,2,1,4,5,6,7,8,9)
    check_trace(p, [3,5,1,5,3,5], q, graph, emit=True)
    require(reachable(graph, p, 1)[q] == 6, "unexpected first distance")
    print("Shortest distance: 6")
    edges = "02 03 04 05 06 07 08 12 14 15 16 17 23 27 28 34 35 36 48 49 56 59 69 78 79 89"
    graph = make_graph(tuple(map(int, edge)) for edge in edges.split())
    p, q = (1,6,3,5,9,8,2,7,0,4), (1,5,3,6,9,8,2,7,0,4)
    check_trace(p, [7,1,9,1,7], q, graph, emit=True)
    require(reachable(graph, p, 1)[q] == 5, "unexpected second distance")
    fixed = reachable(graph, p, 4)
    require(len(fixed)==4 and q not in fixed, "unexpected fixed-suffix result")
    print("Shortest distance: 5. Holding suffix (2,7,0,4): four states reached; goal absent.")


if __name__ == '__main__':
    run()
