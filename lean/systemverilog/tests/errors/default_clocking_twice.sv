module m(input logic clk);
  default clocking @(posedge clk);
  endclocking
  if (1) begin : g
    default clocking @(negedge clk);
    endclocking
  end
  default clocking @(negedge clk);
  endclocking
endmodule
