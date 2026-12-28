module main(input c);

  // The operands of ?: get the width of the context, and all bits of '1 are
  // set (1800-2017 5.7.1, 11.6.1).
  wire [11:0] w = c ? '1 : '0;
  p0: assert final (w == (c ? 12'hfff : 12'h000));
  p1: assert final ((c ? '1 : '0) == 12'hfff || !c);

  // nested
  wire [11:0] n = c ? (w[0] ? '1 : '0) : '1;
  p2: assert final (n == 12'hfff);

  // packed structs and packed arrays
  struct packed {logic [2:0] a; logic [4:0] b;} s;
  assign s = c ? '1 : '0;
  p3: assert final (s == (c ? 8'hff : 8'h00));

  wire [2:0][3:0] a = c ? '1 : '0;
  p4: assert final (a == (c ? 12'hfff : 12'h000));

  // one operand has a width
  wire [11:0] o = c ? '1 : 12'h000;
  p5: assert final (o == (c ? 12'hfff : 12'h000));

  p6: assert final (w == c);

endmodule
