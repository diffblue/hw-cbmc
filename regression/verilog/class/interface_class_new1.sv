interface class myClass;
endclass

module main;
  myClass x;
  // 1800-2017 8.26.5: an interface class cannot be instantiated
  initial x = new;
endmodule
