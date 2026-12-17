// Real constants (11.2.1, 6.12): real parameters, real arithmetic, and
// the conversions of 6.12.2 and 20.5.
module const_real #(parameter real PERIOD = 6.4) ();
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  parameter real COUNT = 125000 / PERIOD;
  parameter W = $clog2($rtoi(COUNT));
  reg [W-1:0] r;
  `CHECK(c1, $bits(r) == 15 && COUNT == 19531.25)
  // an implicitly typed parameter takes the real type of its value
  parameter HALF = PERIOD / 2;
  `CHECK(c2, HALF == 3.2 && $bits(HALF) == 64)
  // conversion to an integer rounds to the nearest, away from zero on
  // ties (6.12.2); $rtoi truncates (20.5)
  localparam int R1 = 2.5;
  localparam int R2 = -2.5;
  localparam int R3 = 2.4999;
  `CHECK(c3, R1 == 3 && R2 == -3 && R3 == 2)
  `CHECK(c4, $rtoi(2.9) == 2 && $rtoi(-2.9) == -2 && $itor(7) == 7.0)
  // mixed integer and real operands are real (11.3.1)
  `CHECK(c5, 1 / 2 == 0 && 1 / 2.0 == 0.5 && 3 + 0.5 > 3)
  // real functions
  `CHECK(c6, $floor(2.7) == 2.0 && $ceil(2.1) == 3.0 && $sqrt(16.0) == 4.0 && $pow(2, 10) == 1024.0)
  `CHECK(c7, $ln(1.0) == 0.0 && $log10(1000.0) > 2.99 && $log10(1000.0) < 3.01)
  `CHECK(c8, $realtobits(1.0) == 64'h3FF0000000000000 && $bitstoreal(64'h4000000000000000) == 2.0)
  // a real value assigned to a vector parameter
  localparam logic [7:0] V = 255.6;
  `CHECK(c9, V == 8'd0)
  // a real parameter of an instance
  sub #(.F(2.5)) u ();
  `CHECK(c11, $bits(u.v) == 6)
  // shortreal
  localparam shortreal S = 0.1;
  `CHECK(c12, S != 0.1 && S > 0.0999 && S < 0.1001)
  // a constant function with real arithmetic
  function automatic int ticks(real period_ns, real total_ns);
    real t = total_ns / period_ns;
    return $rtoi(t);
  endfunction
  `CHECK(c13, ticks(2.5, 100.0) == 40)
endmodule

module sub #(parameter real F = 1.0) ();
  logic [$rtoi(F * 2):0] v;
endmodule
