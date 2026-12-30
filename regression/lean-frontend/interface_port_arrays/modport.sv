interface pif;
  logic [7:0] a;
  modport snk(input a);
endinterface

module main(pif.snk b[2]);
  assign b[0].a = 1;
endmodule
