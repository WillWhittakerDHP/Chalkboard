# Shared work while uses come and go (CE-46, a disposable experiment; not for main)

A package kept as a repository of its own (`make_package.sh DIR` makes commit 2580c7cf9f8629b8919f39ba9af4b093cadbc184
wherever it is run), one independent reference in another language (`trial/reference.py`), and two users of that one commit:
the Bench, and a consumer that runs the Scheduler's own `settleFrequencies` read from a checkout (468cb9f4).

    sh make_package.sh /tmp/pkg; export SHARED_WORK=/tmp/pkg SCHEDULER=<a Cascade-Scheduler checkout>
    python3 build.py 2580c7cf9f8629b8919f39ba9af4b093cadbc184
    CascadeLab/bin/cascadelab trial run <this directory>/trial
    python3 consumer/expected.py trial | node --no-warnings --experimental-transform-types consumer/consume.mjs
    python3 retained.py trial

`consumer.json` and `retained.json` are what the last two gave with Node 22.24.0 and Python 3.13.18.
