module main(input clk);

  reg [7:0] c = 0;

  always @(posedge clk)
    c <= c + 1;

  // expected to pass
  p0: assert property (case (c) 0: nexttime c == 1; default: c != 0; endcase);

  // expected to fail when c reaches 3
  p1: assert property (case (c) 0: nexttime c == 1; default: c != 3; endcase);

  // expected to pass
  p2: assert property (case (c) 0, 1: c < 2; default: c >= 2; endcase);

  // The default applies when no pattern matches, irrespective of its
  // position among the case items.  Expected to pass.
  p3: assert property (case (c) default: c >= 2; 0, 1: c < 2; endcase);

  // The colon after default is optional.  Expected to fail when c
  // reaches 3.
  p4: assert property (case (c) 0: nexttime c == 1; default c != 3; endcase);

endmodule
