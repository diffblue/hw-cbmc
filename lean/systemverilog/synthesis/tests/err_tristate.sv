// Tri-state buffers and driven inout ports are rejected explicitly.
module err_tristate(input logic en, a, inout wire p, output wire y);
  bufif1 b0(y, a, en);
  assign p = a;
endmodule
