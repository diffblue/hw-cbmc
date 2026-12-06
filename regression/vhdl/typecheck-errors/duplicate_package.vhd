-- IEEE 1076-2008 13.1: primary units in a given library shall have
-- distinct simple names; package pk is a homograph of entity pk.
entity pk is
end;
package pk is -- illegal: already declared
end;
architecture rtl of pk is
begin
end;
