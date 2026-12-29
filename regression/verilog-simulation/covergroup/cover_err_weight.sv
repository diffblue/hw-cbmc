// Covergroups (19.7): a weight is a non-negative integral value (exit
// code 3, the message is in cover_err_weight.stderr).
module top;
  bit [1:0] a;
  covergroup cg (int w) with function sample();
    coverpoint a { option.weight = w; }
  endgroup
  cg g1 = new(0);
  cg g2;
  initial begin
    $display("before");
    g2 = new(-1);
    $display("not reached");
  end
endmodule
