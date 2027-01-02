package pkg;
  parameter string PS = "pkg";
endpackage

module sub #(parameter string S = "a", parameter N = 2);

  p0: assert final (S == "abc");
  p1: assert final (S != "abc");
  p2: assert final (S < "abd" && S > "abb");
  p3: assert final ({S, "d"} == "abcd");
  p4: assert final (S.len() == N);
  p5: assert final ((N == 3 ? S : "z") == "abc");
  p6: assert final (S[0] == "a");
  p7: assert final (S inside {"abc", "d"});

endmodule

module main;

  import pkg::*;

  localparam string L = {PS, "x"};

  sub #("abc", 3) s();

  p0: assert final (L == "pkgx");
  p1: assert final (pkg::PS == "pkg");
  p2: assert final ($bits(L) == 32);

  initial begin
    localparam string M = "m";
    p3: assert(M == "m");
  end

endmodule
