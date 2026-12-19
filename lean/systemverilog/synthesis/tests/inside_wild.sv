// inside (11.4.13): a set member with x or z bits matches like ==?
// (11.4.6), its x and z bits are wildcards; a range [lo:hi] matches
// lo <= a <= hi; ==? and !=? with a constant right operand.
module inside_wild(input logic [3:0] a, b,
              output logic m1, m2, m3, w1, w2);
  assign m1 = a inside {4'b1?0?, 4'd3};
  assign m2 = a inside {[4'd5:4'd7], b};
  assign m3 = a inside {4'bxx11, 4'b0z00};
  assign w1 = a ==? 4'b1x1z;
  assign w2 = a !=? 4'b?0?0;
endmodule
