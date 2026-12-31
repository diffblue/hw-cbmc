typedef struct packed {
  logic [1:0] hi;
  logic lo;
} t;

module main(input clk, input x);

  logic [1:0][3:0] descending = 8'b1000_0110;
  logic [0:1][0:3] ascending = 8'b1000_0110;
  logic [3:1][2:0] offset = 9'b100_011_010;
  logic [1:0][0:1][2:0] mixed = 12'b100_011_010_001;
  t [1:0] structs = 6'b101_110;
  union packed { logic [2:0] a; t b; } u = 3'b100;
  logic [1:0][1:0] unpacked [0:1] = '{4'b1000, 4'b0110};

  // expected to fail
  p0: assert property (@(posedge clk) x);

endmodule
