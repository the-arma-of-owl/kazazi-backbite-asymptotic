#!/bin/sh
# run several kd jobs sequentially: run_kd_chain.sh cap in1 out1 in2 out2 ...
cap=$1; shift
while [ $# -ge 2 ]; do /home/user/matematik/kazazi/attack/D_deficient/code/kd R "$cap" < "$1" > "$2" 2>&1; shift 2; done
