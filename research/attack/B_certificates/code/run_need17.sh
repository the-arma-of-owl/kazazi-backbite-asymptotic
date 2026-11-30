#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
cp ../data/klb_needed3_keys.pkl ../data/klb_needed3_keys_n13.pkl
python3 klb_scheme3.py 17 > ../logs/klb_scheme3_n17.log 2>&1
python3 -c "
import pickle
a = pickle.load(open('../data/klb_needed3_keys_n13.pkl','rb')); b = pickle.load(open('../data/klb_needed3_keys.pkl','rb'))
print('n13', len(a), 'n17', len(b), 'equal', a == b)
" >> ../logs/klb_scheme3_n17.log 2>&1
