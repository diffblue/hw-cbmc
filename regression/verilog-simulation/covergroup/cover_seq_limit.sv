// Covergroups: the number of sequences of a transition bin is limited to
// 4096 (an implementation limit, 19.5.2), and the limit is checked before
// the sequences are built: the 4096 values with the 4095 repetition
// counts (about 2^24 sequences) are reported at once (exit code 3; the
// message is in cover_seq_limit.stderr).  ([0:4095] [* 1:4096]) is
// rejected by svtype: it has a transition of the length 0.
module top;
  bit [11:0] a;
  covergroup cg with function sample();
    coverpoint a {
      bins b[] = ([0:4095] [* 2:4096]);
    }
  endgroup
  cg g;
  initial begin
    $display("before");
    g = new;
    $display("not reached");
  end
endmodule
