interface pif;
  logic [7:0] a;
endinterface

module main;
  pif arr[0:1]();
  p0: assert final (arr[2].a == 0);
endmodule
