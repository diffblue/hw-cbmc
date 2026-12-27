class myClass;
  int x;

  task set_x(input int value);
    x = value;
  endtask

  task automatic set_x2(input int value);
    x = value * 2;
  endtask
endclass

module main;
  myClass c = null;
endmodule
