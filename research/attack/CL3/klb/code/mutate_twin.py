"""Mutation tests for the twin (RL / RL_S / IND) steps of verify_cert2.py.
Part 1: unit tests of twin_step on hand-made arrangements, one per condition (b)-(e).
Part 2: whole-certificate mutations on certs/rls_named_d3.json and the KL_b a2os certificates."""
import sys, json, copy, random
sys.path.insert(0, 'code')
import verify_cert2 as V

def W_of(kinds, xp, E=(), N=(), T0=(), M0=()):
    return V.Wd(list(kinds), list(xp), list(E), list(N), list(T0), list(M0))
res = []
def expect(name, got, want):
    res.append((name, got == want)); print('%-70s %s' % (name, 'ok' if got == want else 'FAILED (got %r)' % got))

# world: items 0 P, 1 P, 2 S, 3 P, 4 P(v), 5 P(b); M0 = {1,2,3}
W = W_of('PPSPPP', [0, 3, ~2, 1, 4, 5], E=[(4, 5)], M0=[1, 2, 3])
Z1 = (0, 1, 2, 3, 4, 5); Z2 = (0, 3, ~2, 1, 4, 5)
V.TWIN = 'a2o'; V.TWIN_S = False
expect('(b) exact reversal of run 1..3 accepted (a2o)', V.twin_step(W, Z1, Z2), True)
expect('(b) not a reversal (segment not flipped) rejected', V.twin_step(W, Z1, (0, 3, 2, 1, 4, 5)), False)
expect('(b) not a reversal (two runs changed) rejected', V.twin_step(W, Z1, (0, 3, ~2, 1, 5, 4)), False)
expect('(c) run starting at position 0 rejected', V.twin_step(W, Z1, (3, ~2, 1, 0, 4, 5)), False)
expect('(c) anchor inside the run rejected', V.twin_step(W, (0, 1, 2, 3, 5, 4), (0, 1, 2, 3, 4, 5)), False)
V.TWIN_S = True
expect('(d) RL_S: next item 4 known ~ b: accepted', V.twin_step(W, Z1, Z2), True)
# T = (4, 5) with 5 ~ b: the item after the run is 4; 4 ~ b only if stated as a fact
W_T2 = W_of('PPSPPPP', [0, 3, ~2, 1, 4, 5, 6], E=[(4, 6)], M0=[1, 2, 3])
W_noE = W_of('PPSPPPP', [0, 3, ~2, 1, 4, 5, 6], E=[], M0=[1, 2, 3])
expect('(d) RL_S: next item 4 stated ~ b: accepted', V.twin_step(W_T2, (0, 1, 2, 3, 4, 5, 6), (0, 3, ~2, 1, 4, 5, 6)), True)
expect('(d) RL_S: next item 4 not known ~ b: rejected', V.twin_step(W_noE, (0, 1, 2, 3, 4, 5, 6), (0, 3, ~2, 1, 4, 5, 6)), False)
V.TWIN = 'a2o'; V.TWIN_S = False
expect('(d) plain RL (no S condition) accepts it', V.twin_step(W_noE, (0, 1, 2, 3, 4, 5, 6), (0, 3, ~2, 1, 4, 5, 6)), True)
V.TWIN_S = True
W_b = W_of('PPPSPP', [0, 4, 1, 2, 3, 5], E=[], M0=[])
expect('(d) RL_S: run directly before b accepted', V.twin_step(W_b, (0, 4, 1, 2, 3, 5), (0, 4, ~3, 2, 1, 5)), True)
V.TWIN_S1 = True
expect('(d1) RL_S1: part after the run = one point (4), accepted', V.twin_step(W, Z1, Z2), True)
expect('(d1) RL_S1: part after the run = two items, rejected', V.twin_step(W_T2, (0, 1, 2, 3, 4, 5, 6), (0, 3, ~2, 1, 4, 5, 6)), False)
W_seg = W_of('PPSPSP', [0, 3, ~2, 1, 4, 5], E=[], M0=[1, 2, 3])
expect('(d1) RL_S1: part after the run = one segment, rejected', V.twin_step(W_seg, (0, 1, 2, 3, 4, 5), (0, 3, ~2, 1, 4, 5)), False)
V.TWIN_S1 = False
V.TWIN = 'ind'; V.TWIN_S = True
expect('(e) IND: run == M0 rejected', V.twin_step(W, Z1, Z2), False)
expect('(e) IND: run {2,3} (proper subset) accepted', V.twin_step(W, (0, 1, 2, 3, 4, 5), (0, 1, 3, ~2, 4, 5)), True)
W2 = W_of('PPSPPPP', [0, 1, 2, 3, 4, 5, 6], E=[(5, 6)], M0=[1, 2, 3])
# run {0? no} run {3,4}: extra {4} (point), missing {1,2}: 1 < 2 accepted
expect('(e) IND: run {3,4}, extra point 4, missing {1,2}: accepted', V.twin_step(W2, (0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 4, 3, 5, 6)), True)
# run {2,3,4}: extra {4}, missing {1}: 1 < 1 false
expect('(e) IND: run {2,3,4}, extra 1 vs missing 1: rejected', V.twin_step(W2, (0, 1, 2, 3, 4, 5, 6), (0, 1, 4, 3, ~2, 5, 6)), False)
W3 = W_of('PPSPSPP', [0, 1, 2, 3, 4, 5, 6], E=[(5, 6)], M0=[1, 2, 3])
# run {3,4} with 4 a segment outside M0: rejected (segment of unknown length)
expect('(e) IND: run containing a segment outside M0: rejected', V.twin_step(W3, (0, 1, 2, 3, 4, 5, 6), (0, 1, 2, ~4, 3, 5, 6)), False)
# M0 tracked through refinement: refine segment 2 of W into P,P and check M0
W4, _, _, ids = V.refine(W, 2, ['P', 'P'], (), ())
expect('(e) refinement keeps M0 = parts of the root block', sorted(W4.M0) == [1, 2, 3, 4], True)

# (f) lexicographic IND: same block items, strictly shorter front part
V.TWIN = 'ind'; V.TWIN_S = False; V.TWIN_S1 = False; V.TWIN_LEX = True
# world: A = items 0,1,2 (A0), B = items 3,4,5 (M0), C = item 6, b = 7
WL = V.Wd(list('PPPPSPPP'), [0, 1, 2, 5, ~4, 3, 6, 7], [], [], [], [3, 4, 5], [0, 1, 2])
# arrangement with front part (2) only (one A0 item, two A0 items moved after the block): run = M0
z1 = (2, 3, 4, 5, 1, 0, 6, 7); z2 = (2, 5, ~4, 3, 1, 0, 6, 7)
expect('(f) LEX: run = M0, front part {2} (1 < 3 items): accepted', V.twin_step(WL, z1, z2), True)
z1b = (6, 2, 1, 0, 3, 4, 5, 7); z2b = (6, 2, 1, 0, 5, ~4, 3, 7)
expect('(f) LEX: run = M0, front part has the extra point 6 and all of A0: rejected', V.twin_step(WL, z1b, z2b), False)
z1c = (0, 3, 4, 5, 6, 1, 2, 7); z2c = (0, 6, 5, ~4, 3, 1, 2, 7)
expect('(f) LEX: run = M0 + {6} (bigger block): rejected', V.twin_step(WL, z1c, z2c), False)
WL2 = V.Wd(list('PSPPSPPP'), [0, 1, 2, 5, ~4, 3, 6, 7], [], [], [], [3, 4, 5], [0, 1, 2])
z1d = (6, 2, 3, 4, 5, 1, 0, 7); z2d = (6, 2, 5, ~4, 3, 1, 0, 7)
expect('(f) LEX: front part {6,2}: extra point 6 vs missing {0, S1}: accepted (1 < 2)', V.twin_step(WL2, z1d, z2d), True)
z1e = (1, 2, 3, 4, 5, 6, 0, 7); z2e = (1, 2, 5, ~4, 3, 6, 0, 7)
expect('(f) LEX: front part {S1, 2} vs A0: missing {0} only, extra none: accepted', V.twin_step(WL2, z1e, z2e), True)
V.TWIN_LEX = False
expect('(f) without LEX the same step is rejected', V.twin_step(WL, z1, z2), False)

# (g) RL_b mode: the run must be followed directly by b
V.TWIN = 'a2o'; V.TWIN_S = False; V.TWIN_S1 = False; V.TWIN_LEX = False; V.TWIN_B = True
Wb = V.Wd(list('PPSPPP'), [0, 4, ~3, 2, 1, 5], [], [], [])
expect('(g) RL_b: run (1,S2,3,4) directly before b: accepted', V.twin_step(Wb, (0, 1, 2, 3, 4, 5), (0, 4, 3, ~2, 1, 5)), True)
expect('(g) RL_b: run (1,2) followed by S3: rejected', V.twin_step(Wb, (0, 1, 2, 3, 4, 5), (0, 2, 1, 3, 4, 5)), False)
expect('(g) RL_b: run (S2,3) followed by a point 4: rejected', V.twin_step(Wb, (0, 1, 2, 3, 4, 5), (0, 1, 3, ~2, 4, 5)), False)
V.TWIN_B = False
# (h) inds1b: RL_b for any size, else IND with C a single point
V.TWIN = 'ind'; V.TWIN_S1B = True
Wh = V.Wd(list('PPSPPP'), [0, 3, ~2, 1, 4, 5], [], [], [], [1, 2, 3])
expect('(h) inds1b: run = M0 directly before... no: run (1,2,3) followed by point 4: IND needs smaller block: rejected',
       V.twin_step(Wh, (0, 1, 2, 3, 4, 5), (0, 3, ~2, 1, 4, 5)), False)
expect('(h) inds1b: run (1,2,3,4) directly before b (any size): accepted', V.twin_step(Wh, (0, 1, 2, 3, 4, 5), (0, 4, 3, ~2, 1, 5)), True)
expect('(h) inds1b: run (2,3) (smaller than M0) followed by point 4: accepted', V.twin_step(Wh, (0, 1, 2, 3, 4, 5), (0, 1, 3, ~2, 4, 5)), True)
Wh2 = V.Wd(list('PPSPSP'), [0, 3, ~2, 1, 4, 5], [], [], [], [1, 2, 3])
expect('(h) inds1b: run (2,3) followed by a segment: rejected', V.twin_step(Wh2, (0, 1, 2, 3, 4, 5), (0, 1, 3, ~2, 4, 5)), False)
V.TWIN_S1B = False

# Part 2: whole-certificate mutations
def run_check(data, mode_args):
    V.STATS = {'leaf': 0, 'finite': 0, 'split': 0, 'cases': 0, 'steps': 0}
    V.ROTB = True; V.TWIN = None; V.TWIN_S = False
    for a in mode_args:
        if a in ('a2o', 'ind'): V.TWIN = a
        if a in ('a2os', 'inds'): V.TWIN = a[:-1]; V.TWIN_S = True
    try:
        for root in data['roots']:
            Wc = V.check(root['cert'], 1, None, 12)
            rw = root['world']
            R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else ())
            assert R.key() == Wc.key(), 'root differs'
        return True
    except AssertionError as e:
        return False
d = json.load(open('certs/rls_named_d3.json'))
expect('cert rls_named_d3 accepted with inds', run_check(d, ['inds']), True)
expect('cert rls_named_d3 rejected without twin mode', run_check(d, []), False)
# mutation: enlarge M0 claim at every node of one root -> the root key no longer matches the stated world
def walk_nodes(n):
    yield n
    if n['t'] == 'split':
        for c in n['ch']: yield from walk_nodes(c)
def has_twin(root, s_mode=True):
    for n in walk_nodes(root['cert']):
        if n['t'] != 'leaf': continue
        w = n['w']; Wn = V.Wd(w[0], w[1], [tuple(e) for e in w[2]], [tuple(e) for e in w[3]], w[4], w[5] if len(w) > 5 else ())
        ch = [V.norm(Wn, z) for z in n['chain']]
        for z1, z2 in zip(ch, ch[1:]):
            if V.jdist(Wn, z1, z2) > 1 and not (V.cycle_canon(Wn, z1) is not None and V.cycle_canon(Wn, z1) == V.cycle_canon(Wn, z2)):
                return True
    return False
V.TWIN = 'ind'; V.TWIN_S = True
roots_tw = [r for r in d['roots'] if has_twin(r)]
print('roots with twin steps:', len(roots_tw))
for r in roots_tw[:4]:
    # (e) shrink M0 to the run items in all nodes: steps whose run equals M0 must be rejected
    m = copy.deepcopy(r)
    for n in walk_nodes(m['cert']):
        if len(n['w']) > 5: n['w'][5] = n['w'][5][:1]   # M0 := first item only
    m['world'][5] = m['world'][5][:1]
    expect('mutation M0 shrunk to one item in root idx %d rejected' % r['idx'], run_check({'roots': [m]}, ['inds']), False)
    # (d) drop known facts making the next item adjacent to b: remove all E facts touching the anchor
    m = copy.deepcopy(r)
    for n in walk_nodes(m['cert']):
        rr = len(n['w'][0]) - 1
        n['w'][2] = [e for e in n['w'][2] if rr not in e]
    rr = len(m['world'][0]) - 1
    m['world'][2] = [e for e in m['world'][2] if rr not in e]
    got = run_check({'roots': [m]}, ['inds'])
    print('   (info) facts at b removed in root idx %d: %s' % (r['idx'], 'accepted (no step needed them)' if got else 'rejected'))
print('ALL OK' if all(ok for _, ok in res) else 'SOME FAILED')
