package my_pkg;
  class Base;
  endclass
  class ParamBase #(parameter int N = 1);
  endclass
endpackage

// 1800-2017 8.13: the base class may be given with a package scope
class Foo extends my_pkg::Base;
endclass

class Bar extends my_pkg::ParamBase #(2);
endclass

module main;
endmodule
