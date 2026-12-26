module main(input [3:0] a);
  reg [1:0] b;

  // 1800-2017 12.5.4 set membership case statement
  always_comb
    case(a) inside
      1, 3: b = 1;
      4'b01??, [9:10]: b = 2;
      default b = 3;
    endcase

  p1: assert property (a == 1 -> b == 1);
  p2: assert property (a == 3 -> b == 1);
  p3: assert property (a == 5 -> b == 2);
  p4: assert property (a == 10 -> b == 2);
  p5: assert property (a == 2 -> b == 3);
  p6: assert property (a == 11 -> b == 3);
  p7: assert property (a == 5 -> b == 1);
endmodule
