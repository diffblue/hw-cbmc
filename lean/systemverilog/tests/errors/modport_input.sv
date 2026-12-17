interface simple_if;
  logic a, b;
  modport rd (input a, output b);
endinterface
module user(simple_if.rd p);
  assign p.a = 1'b0;
endmodule
