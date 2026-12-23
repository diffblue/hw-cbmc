module main(input clk, input [7:0] d);
  reg [7:0] r;
  reg q;
  always @(posedge clk) begin
    r <= d;
    q <= r[0];
  end
endmodule
