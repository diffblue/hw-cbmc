// always_ff cannot have blocking timing controls (9.2.2.4)
module m(input logic clk, output logic q);
  always_ff @(posedge clk) begin
    #1 q <= 1;
  end
endmodule
