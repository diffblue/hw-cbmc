// The elements of m are read and written through auxiliary wires that
// read m itself.
module main(input en, input [7:0] c);
  logic [7:0] m [0:3];
  always_comb
    for(int i = 0; i < 16; i++)
      if(en) m = '{m[1], c, m[0], m[2]};
  p0: assert final (!en || m[1] == c);
  q0: assert final (m[1] == c);
endmodule
