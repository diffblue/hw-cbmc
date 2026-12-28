// an element of an array of instances as the target instance (23.11,
// A.1.4): the bound instance is elaborated in the element, where its
// name clashes
module chk; endmodule
module leaf;
  logic val;
endmodule
module top;
  leaf arr [1:0] ();
  bind arr[1] chk val();
endmodule
