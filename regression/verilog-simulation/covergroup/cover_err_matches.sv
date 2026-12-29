// Covergroups (19.6.1.2): the number of a matches clause is a positive
// integer or $ (exit code 3, the message is in cover_err_matches.stderr).
module top;
  bit [1:0] a, b;
  covergroup cg (int n) with function sample();
    x : cross a, b { bins s = x with (a == b) matches n; }
  endgroup
  cg g1 = new(1);
  cg g0;
  initial begin
    $display("before");
    g0 = new(0);
    $display("not reached");
  end
endmodule
