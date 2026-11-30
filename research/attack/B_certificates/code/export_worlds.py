"""export worlds to the text format read by c/cprove"""
import sys, anch
def wline(W):
    parts = [str(W.r), ''.join(W.kinds)] + [str(s) for s in W.xp]
    E = sorted(W.E); N = sorted(W.N); T = sorted(W.T0)
    parts += [str(len(E))] + ['%d %d' % e for e in E] + [str(len(N))] + ['%d %d' % e for e in N] + [str(len(T))] + [str(t) for t in T]
    return ' '.join(parts)
if __name__ == '__main__':
    what = sys.argv[1]; out = sys.argv[2]
    if what.startswith('pure'):
        from worldgen import pure_worlds
        ws = pure_worlds(int(what[4:]))
    elif what == 'klb':
        from klb import klb_worlds
        ws = [w for w, c in sorted(klb_worlds(13).values(), key=lambda t: (t[0].r, t[0].key()))]
    elif what == 'kl':
        from klgen import all_kl_worlds
        ws = [w for w, c in sorted(all_kl_worlds(14).values(), key=lambda t: (t[0].r, t[0].key()))]
    with open(out, 'w') as f:
        for W in ws: f.write(wline(W) + '\n')
    print(len(ws), 'worlds written')
