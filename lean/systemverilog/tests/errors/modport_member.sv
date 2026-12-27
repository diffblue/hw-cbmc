interface simple_if;
  logic a, b, c;
  modport rd (input a, output b);
endinterface
module user(simple_if.rd p, output logic y);
  assign y = p.c;
endmodule
