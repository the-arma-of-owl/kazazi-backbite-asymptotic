import json, sys
sys.path.insert(0, 'code')
import verify_cert2 as V
def walk(node, out):
    w = node['w']; W = V.Wd(w[0], w[1], [tuple(e) for e in w[2]], [tuple(e) for e in w[3]], w[4], w[5] if len(w) > 5 else ())
    if node['t'] == 'leaf':
        K = V.known(W); ch = [V.norm(W, z) for z in node['chain']]
        for z1, z2 in zip(ch, ch[1:]):
            if V.jdist(W, z1, z2) <= 1: continue
            c1 = V.cycle_canon(W, z1); c2 = V.cycle_canon(W, z2)
            if c1 is not None and c1 == c2: continue
            V.TWIN = 'a2o'
            if V.twin_step(W, z1, z2):
                r = len(z1); diff = [t for t in range(r) if z1[t] != z2[t]]; a, c = diff[0], diff[-1]
                out.append((W.k, z1, a, c, r))
    elif node['t'] == 'split':
        for ch in node['ch']: walk(ch, out)
d = json.load(open(sys.argv[1]))
for i, root in enumerate(d['roots']):
    out = []; walk(root['cert'], out)
    print('root', i, 'twin steps', len(out))
    for k, z, a, c, r in out[:6]:
        print('   kinds', ''.join(k), 'Z1', z, 'run', a, c, 'T-len(items)', r-2-c, 'F-len(items)', a)
