// Clocking blocks with clockvars are not simulated: svsim reports an
// unsupported construct (exit code 3).
module top;
  logic clk = 0, a;
  clocking ck @(posedge clk);
    input a;
  endclocking
  initial $display("%b", a);
endmodule
