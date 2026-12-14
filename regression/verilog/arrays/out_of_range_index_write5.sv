module main(input clk, input we, input [4:0] addr, input [7:0] d,
            input [3:0] raddr, output [7:0] q);

  // An unpacked array with 16 elements, written with a 5-bit index:
  // indices 16 to 31 are out of range. Per 1800-2017 7.4.6, the write
  // then performs no operation.
  reg [7:0] mem [0:15];

  always @(posedge clk)
    if(we) mem[addr] <= d;

  assign q = mem[raddr];

endmodule
