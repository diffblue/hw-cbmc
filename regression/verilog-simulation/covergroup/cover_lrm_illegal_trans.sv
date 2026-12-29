// Covergroups (19.5.6): an illegal transition is a run-time error.
module top;
  bit [3:0] b;
  covergroup cg3 with function sample();
    coverpoint b
    {
      illegal_bins bad_trans = (4=>5=>6);
      bins all = {[0:15]};
    }
  endgroup
  cg3 g = new;
  initial begin
    b = 4; g.sample(); b = 5; g.sample(); b = 5; g.sample();
    b = 4; g.sample(); b = 5; g.sample();
    $display("reached");
    b = 6; g.sample();
    $display("not reached");
  end
endmodule
