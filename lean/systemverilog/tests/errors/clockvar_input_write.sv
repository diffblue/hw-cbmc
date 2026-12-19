module top(input clk, input a);
  clocking ck @(posedge clk);
    input a;
  endclocking
  initial ck.a <= 1;
endmodule
