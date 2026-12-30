// A defparam of an element of an array of interface instances
interface pif #(parameter P = 1);
  wire [7:0] v = P;
endinterface

module sub(pif s);
  initial #1 $display("%m %0d", s.v);
endmodule

module main;
  pif a[2]();
  defparam a[1].P = 9;
  sub s[2](a);
endmodule
