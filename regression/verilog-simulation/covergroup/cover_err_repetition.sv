// Covergroups (19.5.2): a repetition count is positive (the text names
// no other count), and the first count of a range is not larger than
// the second; with an argument of the covergroup, this is checked when
// the covergroup is constructed (exit code 3, the message is in
// cover_err_repetition.stderr).
module top;
  bit [1:0] a;
  covergroup cg (int n) with function sample();
    ca : coverpoint a { bins b = (1 [* 2:n] => 2); }
  endgroup
  cg g3 = new(3);
  cg g1;
  initial begin
    $display("before");
    g1 = new(1);
    $display("not reached");
  end
endmodule
