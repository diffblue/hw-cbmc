// Covergroups (19.5.2): a transition of the length 0 is illegal; with a
// repetition count that is an argument of the covergroup, it is found
// when the covergroup is constructed (exit code 3, the message is in
// cover_err_trans_length.stderr).
module top;
  bit [1:0] a;
  covergroup cg (int n) with function sample();
    coverpoint a { bins t = (1 [* n]); }
  endgroup
  cg g2 = new(2);       // 1 => 1
  cg g1;
  initial begin
    $display("before");
    g1 = new(1);
    $display("not reached");
  end
endmodule
