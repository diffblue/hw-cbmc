module top(input clk, input a);
  global clocking ck @(posedge clk);
    input a;
  endclocking
endmodule
