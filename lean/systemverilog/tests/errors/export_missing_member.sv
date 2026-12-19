package a; int x; endpackage
package b;
  import a::*;
  export a::y;
endpackage
