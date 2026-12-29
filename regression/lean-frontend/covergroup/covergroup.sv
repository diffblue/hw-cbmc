// Covergroups (1800-2017 clause 19) with the Lean front end: the
// synthesis ignores the covergroup and its instance, and the assertions
// of the design are checked as usual.
module main(input clk, input en);
  reg [1:0] x;
  initial x = 0;
  always @(posedge clk) if(en) x <= x + 1;

  covergroup cg @(posedge clk);
    cp_x: coverpoint x { bins low = {0, 1}; bins high = {[2:3]}; }
    cp_en: coverpoint en;
    xe: cross cp_x, cp_en;
  endgroup

  cg c = new;

  p0: assert property (@(posedge clk) x <= 3);
  p1: assert property (@(posedge clk) x != 2);
endmodule
