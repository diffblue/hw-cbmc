-- IEEE 1076-2008 13.1: primary units in a given library shall have
-- distinct simple names; the second entity declaration is a homograph
-- of the first in the library (12.3).
entity duplicate_entity is
end;
entity duplicate_entity is -- illegal: already declared
end;
architecture rtl of duplicate_entity is
begin
end;
