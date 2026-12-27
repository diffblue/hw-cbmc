// Initial values: of registers (the value at the start), and of variables
// that are never written (constants: a ROM).
module init(input logic clk, input logic [1:0] a, output logic [3:0] q, output logic [7:0] d);
  logic [7:0] rom [0:3];
  initial begin
    rom[0] = 8'h11; rom[1] = 8'h22; rom[2] = 8'h33; rom[3] = 8'h44;
  end
  initial q = 4'd7;
  always_ff @(posedge clk) q <= q + 4'd1;
  assign d = rom[a];
endmodule
