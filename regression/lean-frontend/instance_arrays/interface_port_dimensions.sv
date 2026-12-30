// The array of interface instances connected to the interface port of an
// array of instances has the dimensions of the latter (23.3.3.5).
interface pif;
  logic [7:0] a;
endinterface

module sub(pif s);
endmodule

module main;
  pif arr[0:2]();
  sub s[1:0](.s(arr));
endmodule
