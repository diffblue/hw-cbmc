// always_ff has one and only one event control (9.2.2.4)
module m(input logic clk, output logic q);
  always_ff @(posedge clk) begin
    q <= 0;
    @(negedge clk) q <= 1;
  end
endmodule
