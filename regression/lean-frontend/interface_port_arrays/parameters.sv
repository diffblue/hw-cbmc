interface pif #(P = 1);
  logic [7:0] a;
  modport snk(input a);
endinterface

module sub(pif b[0:1]);
endmodule

module main;
  pif x();
  pif #(2) y();
  sub s('{x, y});
endmodule
