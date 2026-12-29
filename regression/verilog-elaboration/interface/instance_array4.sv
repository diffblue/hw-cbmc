// An array of module instances whose interface port is connected to an
// array of interface instances of another size.
interface pif;
  logic [7:0] a;
endinterface

module sub(pif s);
endmodule

module main;
  pif arr[0:2]();
  sub s[1:0](.s(arr));
endmodule
