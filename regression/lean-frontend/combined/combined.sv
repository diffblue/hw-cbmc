// An asynchronous reset, a latch, a memory and arithmetic, checked with
// both front ends (builtin*.desc and lean*.desc).
module combined(
  input clk, input rst_n, input en, input we,
  input [1:0] addr, input [7:0] a, input [7:0] b);

  // a counter with an asynchronous reset that saturates at 100
  reg [7:0] cnt;
  initial cnt = 0;
  always @(posedge clk or negedge rst_n)
    if(!rst_n)
      cnt <= 0;
    else if(cnt != 100)
      cnt <= cnt + 1;

  // a latch
  reg [7:0] l;
  always @(*)
    if(en)
      l = a;

  // a memory with a write port and a read port
  reg [7:0] mem[0:3];
  integer i;
  initial for(i = 0; i < 4; i = i + 1) mem[i] = 0;
  always @(posedge clk)
    if(we)
      mem[addr] <= a;
  wire [7:0] rd = mem[addr];

  // arithmetic
  wire [15:0] prod = a * b;
  wire [7:0] q = b != 0 ? a / b : 8'hff;
  wire [7:0] r = b != 0 ? a % b : 8'h00;
  wire div_ok = b == 0 || q * b + r == a;
  wire signed [7:0] sa = a;
  wire sign_ok = sa < 0 ? (sa >>> 7) == -1 : (sa >>> 7) == 0;
endmodule
