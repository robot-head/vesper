# Tempest replica under Maelstrom

`@vesper-test/tempest-replica-maelstrom` is a [Maelstrom](https://github.com/jepsen-io/maelstrom)
node that serves the `lin-kv` workload with the node code of
`packages/vesper-tempest-replica`: the same Chorus replica, durable log, Quarry
store and recovery as the live swarm's replica. It runs on Linux.

```text
vesper build packages/vesper-tempest-replica-maelstrom -o vesper-tempest-replica-maelstrom
maelstrom test -w lin-kv --bin "$PWD/vesper-tempest-replica-maelstrom" \
    --node-count 5 --concurrency 4n --time-limit 60 --rate 100 \
    --nemesis partition --nemesis-interval 5
```

Maelstrom 0.2.4 needs a Java runtime, and gnuplot and Graphviz for its plots.
It exits 0 when the history of every key is linearizable.

## What the package adds to the replica

The replica takes one request at a time and never acts by itself. The package
drives it with the requests the live swarm's coordinator sends, and supplies
what a deployment needs around them:

- a follower that hears from no leader for 0.5 to 1 second campaigns;
- a leader sends each follower its log, or a heartbeat, every 50 ms, and sends
  the entry before at once to a follower that refuses a batch;
- a new leader appends an empty command, which commits what earlier terms left;
- every operation, reads included, is a log entry, answered when it is applied,
  so a leader cut off from the majority answers nothing;
- a node that is not the leader sends a client's request on to the one it
  knows, and otherwise answers `temporarily-unavailable`.

A command is one 64-bit log word, so a key is below 2^29 and a value below
2^16. Other keys and values are answered `not-supported`. The registers are
rebuilt from the applied entries.

## Limits

Maelstrom's faults are network partitions and latency. It does not crash or
restart nodes, so recovery from the two stores is covered by the live swarm
and by `packages/vesper-tempest-replica-sim`, not here. The node has no
pre-vote, so one that returns from a partition can force an election. The
cluster has 3, 5 or 7 nodes.

Each node keeps its stores in a directory of its own under
`$VESPER_TEMPEST_DIR`, or `/tmp`. It removes the directory when its input
closes; Maelstrom ends nodes without closing it, so those directories stay.
