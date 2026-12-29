// The task reads and writes s, which is assigned by the combinational
// process that calls it.
module main(input en, input [7:0] c);

  logic [15:0] s;

  task rotate;
    for(int i = 0; i < 24; i++)
      if(en)
        s = {s[7:0], 8'(s[15:8] + c)};
  endtask

  always_comb rotate();

  p0: assert final (!en || s[7:0] == c);
  q0: assert final (s == 0);

endmodule
