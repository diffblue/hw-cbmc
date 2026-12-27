// a top-level module whose parameter has no default: -P gives the value
// (6.20.2, 23.3.1)
module nodefault #(parameter int N) (output logic [N-1:0] v);
  assign v = '0;
endmodule
