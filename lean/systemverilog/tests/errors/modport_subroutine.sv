interface ifc;
  int v;
  task setup();
    v = 3;
  endtask
  modport mp(input v);
endinterface
module user(ifc.mp a);
  initial a.setup();
endmodule
