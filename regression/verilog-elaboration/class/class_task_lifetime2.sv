class myClass;
  int x;

  task static set_x(input int value);
    x = value;
  endtask
endclass

module main;
  myClass c = null;
endmodule
