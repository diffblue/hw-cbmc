virtual class myClass;
endclass

module main;
  myClass x;
  // 1800-2017 8.21: an abstract class cannot be instantiated
  initial x = new;
endmodule
