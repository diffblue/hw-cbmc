// the actual of a typed formal must be cast compatible (11.12, 6.22.4)
module m;
  string s;
  logic d;
  let nz(int x) = x != 0;
  initial d = nz(s);
endmodule
