module main(input clk, input we, input [1:0] addr, input [15:0] din,
            input [15:0] wmask);

  // as bit_writes_in_loop1, with properties that the netlist engines
  // support
  reg [15:0] ram [0:3];
  reg seen;
  integer i;

  always @(posedge clk)
    if(we)
      for(i = 0; i < 16; i = i + 1)
        if(wmask[i])
          ram[addr][i] <= din[i];

  always @(posedge clk)
    if(we && addr == 3 && wmask[0] && din[0])
      seen <= 1;

  initial ram[3] = 0;
  initial seen = 0;

  // bit 0 of ram[3] is only set by a write
  p0: assert property (ram[3][0] -> seen);

  // bit 0 of ram[3] can be set
  p1: assert property (!ram[3][0]);

endmodule
