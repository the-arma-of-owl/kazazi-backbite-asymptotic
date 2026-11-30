#!/bin/sh
# usage: launch.sh NAME LOGFILE cmd...
name=$1; log=$2; shift 2
systemd-run --user --unit=kz-cl3-$name -p MemoryMax=3G -p MemorySwapMax=512M --working-directory=/home/user/matematik/kazazi/attack/CL3/code sh -c "$* > /home/user/matematik/kazazi/attack/CL3/logs/$log 2>&1"
