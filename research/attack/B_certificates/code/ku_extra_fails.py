import re
B = '/home/user/matematik/kazazi/attack/B_certificates'
out = []
for p in (0, 1):
    lines = open(B + '/data/ku_extra_p%d.txt' % p).read().split('\n')
    for l in open(B + '/logs/ku_univb_d2_extra_p%d.log' % p):
        m = re.match(r'world (\d+): FAIL', l)
        if m: out.append(lines[int(m.group(1))])
print('extra failures:', len(out))
for q in range(3):
    open(B + '/data/ku_xf_%d.txt' % q, 'w').write('\n'.join(out[q::3]) + '\n')
