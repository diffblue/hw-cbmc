class myClass;
  typedef int arg_type;
  extern task t(arg_type arg);
  extern function int f(arg_type arg);
endclass

// 1800-2017 8.24: the argument types of out-of-block declarations
// are in the scope of the class
task myClass::t(arg_type arg);
endtask

function int myClass::f(arg_type arg);
  return arg;
endfunction

module main;
endmodule
