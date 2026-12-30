// The values of z that are read back are overwritten, and are hence not
// part of the definition of z.
module main(input [7:0] a, output reg [11:0] z);

  task tk(input [7:0] u, output [7:0] v);
    v = u;
  endtask

  always_comb begin
    tk(a, z);
    for(int i = 0; i < 5; i++)
      z[i] = z[11:8] + z;
    z = 0;
  end

  q: assert final (z == 0);

endmodule
