package my_pkg;
  class C;
  endclass
endpackage

class C;
endclass

module main;
  // 1800-2017 A.2.2.1: a class type with a package scope
  my_pkg::C c1;
  C c2;
endmodule
