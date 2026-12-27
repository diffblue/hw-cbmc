module top(input clk);
  clocking ck @(posedge clk);
    input a;
  endclocking
endmodule
